FROM python:3.12-slim

ENV PYTHONDONTWRITEBYTECODE=1 \
    PYTHONUNBUFFERED=1

WORKDIR /app

COPY pyproject.toml README.md LICENSE ./
COPY geode_diagnostics_mcp ./geode_diagnostics_mcp

RUN pip install --no-cache-dir . \
    && useradd --create-home --uid 10001 mcp

USER mcp

ENTRYPOINT ["geode-diagnostics-mcp", "serve"]
